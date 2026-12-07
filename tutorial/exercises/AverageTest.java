// openjml --esc AverageTest.java
public class AverageTest {

    public static void main(String [] argv) {
        Average av = new Average();
        double nan = Double.NaN;
        double res = av.average(2.0, nan);
        System.out.println("Result of calling Average.average is: " + res);

        double pinf = Double.POSITIVE_INFINITY;
        System.out.println("Second result is: " + av.average(pinf, pinf));
    }
}
