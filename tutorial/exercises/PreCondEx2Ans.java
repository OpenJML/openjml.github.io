// openjml --esc PreCondEx2Ans.java
public class PreCondEx2Ans {

    //@ requires !Double.isNaN(balance) && Double.isFinite(balance);
    //@ requires 0.0 <= balance;
    //@ requires !Double.isNaN(price);
    //@ requires 0.0 <= price;
    //@ requires 0 < n;
    //@ requires (price*n) <= balance;
    public double purchase(double balance, double price, int n) {
        double oldBalance = balance;
	balance = balance - (price*n);
        //@ assert 0.0 <= balance <= oldBalance;
	return balance;
    }
}
